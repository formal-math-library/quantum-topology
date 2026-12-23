import Canon.Skein.Cluster.FockGoncharov.Ensemble
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.Coxeter.Basic


noncomputable section

open scoped Pointwise

namespace ClusterEnsemble

def DecoratedSimplex (I V : Type*) [Fintype V] : Type _ :=
  {F : Finset V // F.card + 1 = Fintype.card V} ≃ I

def _root_.AbstractSimplicialComplex.automorphisms {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) : Subgroup (Equiv.Perm ι) :=
  MulAction.stabilizer (Equiv.Perm ι) K.faces

def _root_.PreAbstractSimplicialComplex.finiteTypeFaces {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) : Set (Finset ι) :=
  {t | t ∈ K.faces ∧ {u | u ∈ K.faces ∧ t ⊆ u}.Finite}

namespace Seed

variable {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)

def mutationCoxeterMatrix : CoxeterMatrix {k // k ∉ s.frozen} where
  M := Matrix.of fun k l => if k = l then 1 else 0
  isSymm := Matrix.IsSymm.ext fun k l => by simp only [Matrix.of_apply, eq_comm]
  diagonal k := by simp
  off_diagonal k l h := by simp [h]

abbrev Simplex : Type := s.mutationCoxeterMatrix.Group

def vertexStabilizer (j : I) : Subgroup s.Simplex :=
  Subgroup.closure {w | ∃ k : {k // k ∉ s.frozen}, (k : I) ≠ j ∧
    w = s.mutationCoxeterMatrix.simple k}

abbrev Vertex : Type := Σ j : I, s.Simplex ⧸ s.vertexStabilizer j

def vertex (w : s.Simplex) (j : I) : s.Vertex := ⟨j, (w : s.Simplex ⧸ s.vertexStabilizer j)⟩

def facet (w : s.Simplex) : Finset s.Vertex :=
  Finset.univ.map ⟨s.vertex w, fun _ _ h => congrArg Sigma.fst h⟩

def simplicialComplex : AbstractSimplicialComplex s.Vertex where
  faces := {t | t.Nonempty ∧ ∃ w, t ⊆ s.facet w}
  isRelLowerSet_faces := fun {_} ⟨hn, w, hw⟩ => ⟨hn, fun _ hu hun => ⟨hun, w, hu.trans hw⟩⟩
  singleton_mem := fun ⟨j, q⟩ => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨Finset.singleton_nonempty _, w,
      Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem _ (Finset.mem_univ j))⟩

def dualTree : SimpleGraph s.Simplex :=
  open scoped Classical in
  SimpleGraph.fromRel fun w w' => (s.facet w ∩ s.facet w').card + 1 = Fintype.card I

def dualTreeLabel (w w' : s.Simplex) : Set I := {k | s.vertex w k ∉ s.facet w'}

def matrixMutation (k : I) : Equiv.Perm (Matrix I I ℚ) :=
  Function.Involutive.toPerm (fun ε => Matrix.of fun a b => if a = k ∨ b = k then -ε a b else
    ε a b + (|ε a k| * ε k b + ε a k * |ε k b|) / 2) fun ε => by
    ext a b
    by_cases h : a = k ∨ b = k
    · simp [h]
    · simp only [Matrix.of_apply, if_neg h, or_true, true_or, if_true, abs_neg]; ring

def mutationAction : s.Simplex →* Equiv.Perm (Matrix I I ℚ) :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift ⟨fun k => matrixMutation (k : I), fun k l => by
    by_cases h : k = l
    · subst h
      refine Equiv.ext fun ε => ?_
      simp only [mutationCoxeterMatrix, Matrix.of_apply, if_true, pow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.one_apply]
      exact Function.Involutive.toPerm_involutive _ ε
    · simp [mutationCoxeterMatrix, h]⟩

def exchangeMatrixAt (w : s.Simplex) : Matrix I I ℚ := s.mutationAction w⁻¹ s.ε

def IsAAssignment {K : Type*} [Field K] (A : s.Vertex → K) : Prop :=
  (∀ v, A v ≠ 0) ∧ ∀ (w : s.Simplex) (k : {k // k ∉ s.frozen}),
    A (s.vertex (w * s.mutationCoxeterMatrix.simple k) k) * A (s.vertex w k) =
      ∏ b, A (s.vertex w b) ^ ⌊s.exchangeMatrixAt w k b⌋.toNat +
        ∏ b, A (s.vertex w b) ^ (-⌊s.exchangeMatrixAt w k b⌋).toNat

def IsXAssignment {K : Type*} [Field K] (X : s.Simplex → I → K) : Prop :=
  (∀ w a, X w a ≠ 0) ∧ ∀ (w : s.Simplex) (k : {k // k ∉ s.frozen}) (a : I),
    X (w * s.mutationCoxeterMatrix.simple k) a = if a = k then (X w k)⁻¹ else
      X w a * (1 + X w k ^ (-⌊s.exchangeMatrixAt w a k⌋.sign)) ^ (-⌊s.exchangeMatrixAt w a k⌋)

def faceFlags : Set (Finset s.Vertex × Finset s.Vertex) :=
  open scoped Classical in {p | ∃ w j, p = (s.facet w, (s.facet w).erase (s.vertex w j))}

def clusterFunction (t : Finset s.Vertex × Finset s.Vertex × Finset s.Vertex) (q : ℚ) : Prop :=
  open scoped Classical in ∃ w a b, t = (s.facet w, (s.facet w).erase (s.vertex w a),
    (s.facet w).erase (s.vertex w b)) ∧ q = s.exchangeMatrixAt w a b

def decorationAut : Subgroup (Equiv.Perm s.Vertex) :=
  open scoped Classical in s.simplicialComplex.automorphisms ⊓
  { carrier := {σ | ∀ v, (σ v).1 = v.1}
    mul_mem' := fun hσ hτ v => (hσ _).trans (hτ v)
    one_mem' := fun _ => rfl
    inv_mem' := fun {σ} hσ v => by simpa using (hσ (σ⁻¹ v)).symm }

def per : Subgroup (Equiv.Perm I) := MulAction.stabilizer (Equiv.Perm I) s.frozen

def exchangeStabilizer : Subgroup (Equiv.Perm s.Vertex) :=
  open scoped Classical in s.simplicialComplex.automorphisms ⊓
    ⨅ q : ℚ, MulAction.stabilizer (Equiv.Perm s.Vertex) {t | s.clusterFunction t q}

def coordinateStabilizerA : Subgroup (Equiv.Perm s.Vertex) :=
  s.exchangeStabilizer ⊓ ⨅ (A : s.Vertex → FractionRing (MvPolynomial I ℤ))
    (_ : s.IsAAssignment A ∧ ∀ j, A (s.vertex 1 j) = algebraMap _ _ (MvPolynomial.X (R := ℤ) j))
    (q : FractionRing (MvPolynomial I ℤ)), MulAction.stabilizer (Equiv.Perm s.Vertex) (A ⁻¹' {q})

def coordinateStabilizerX : Subgroup (Equiv.Perm s.Vertex) :=
  open scoped Classical in
  s.exchangeStabilizer ⊓ ⨅ (X : s.Simplex → I → FractionRing (MvPolynomial I ℤ))
    (_ : s.IsXAssignment X ∧ ∀ j, X 1 j = algebraMap _ _ (MvPolynomial.X (R := ℤ) j))
    (q : FractionRing (MvPolynomial I ℤ)), MulAction.stabilizer (Equiv.Perm s.Vertex)
      {p | ∃ w j, p = (s.facet w, (s.facet w).erase (s.vertex w j)) ∧ X w j = q}

def coordinateStabilizer : Subgroup (Equiv.Perm s.Vertex) :=
  s.coordinateStabilizerA ⊓ s.coordinateStabilizerX

abbrev ModularQuotient (G : Subgroup (Equiv.Perm s.Vertex)) : Type :=
  s.exchangeStabilizer ⧸ G.subgroupOf s.exchangeStabilizer

def quotientComplex (G : Subgroup (Equiv.Perm s.Vertex)) :
    PreAbstractSimplicialComplex (MulAction.orbitRel.Quotient G s.Vertex) :=
  open scoped Classical in s.simplicialComplex.toPreAbstractSimplicialComplex.map Quotient.mk''

abbrev clusterComplex := s.quotientComplex s.coordinateStabilizer

def reducedClusterComplex (G : Subgroup (Equiv.Perm s.Vertex)) :
    Set (Finset (MulAction.orbitRel.Quotient G s.Vertex)) :=
  (s.quotientComplex G).finiteTypeFaces

end Seed

end ClusterEnsemble
