import Canon.Published2.DouglasReutter.MoveInvariance

/-!
# Tests for the invariance under a bistellar move

* The 4-simplices that a move exchanges, and those of the (3,3)-move as the source lists them.
* The state sum of the empty complex is one, so that the exchange of the whole boundary of the
  5-simplex for nothing, which is no move, would leave the state sum invariant only when the value
  of this triangulated 4-sphere is one.
-/

namespace Published2.DouglasReutter.MoveInvarianceSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open Geometry.SimplicialComplex
open _root_.DouglasReutter

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

/-- The 4-simplices of the complex that a bistellar move removes are the facets of the 5-simplex
opposite to the vertices in `A`. -/
theorem mem_omittingFaces_iff (A s : Finset (Fin 6)) (hs : s.card = 5) :
    s ∈ (omittingFaces Finset.univ A).faces ↔ ∃ i ∈ A, s = Finset.univ.erase i := by
  obtain ⟨i, rfl⟩ : ∃ i, s = Finset.univ.erase i := by
    revert s
    decide
  have hn : (Finset.univ.erase i).Nonempty := Finset.card_pos.1 (by rw [hs]; norm_num)
  simp only [omittingFaces, Set.mem_ofPred_eq, hn, Finset.subset_univ, true_and,
    Finset.mem_erase, Finset.mem_univ, and_true, not_not]
  refine exists_congr fun j => and_congr_right fun _ => ⟨fun h => h ▸ rfl, fun h => ?_⟩
  by_contra hj
  exact Finset.notMem_erase j Finset.univ (h ▸ Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- The three 4-simplices of the complex `I` of the (3,3)-move. -/
theorem mem_omittingFaces_threeThree (s : Finset (Fin 6)) (hs : s.card = 5) :
    s ∈ (omittingFaces Finset.univ {0, 2, 4}).faces ↔
      s = {1, 2, 3, 4, 5} ∨ s = {0, 1, 3, 4, 5} ∨ s = {0, 1, 2, 3, 5} := by
  rw [mem_omittingFaces_iff _ _ hs]
  revert s
  decide

/-- The state sum of a complex without simplices is one. -/
theorem relativeStateSum_eq_one {V : Type u₁} [LinearOrder V] {K L : PreAbstractSimplicialComplex V}
    (hne : ∀ s, s ∉ K.faces) (ω : Representatives M V) (oK : K.realization.Orientation 4)
    (hK : IsBoundaryPair K L) (Γ₀ : State M L) (x : ∀ κ, Γ₀.AssocSpace true κ)
    (y : ∀ κ, Γ₀.AssocSpace false κ) : relativeStateSum h S ω oK hK Γ₀ x y = 1 := by
  have hO : IsEmpty (OrdSimplex K) := ⟨fun s => hne _ s.support_mem⟩
  have hE : IsEmpty K.OrdEdge := ⟨fun e => hO.false (.edge e)⟩
  have hT : IsEmpty K.OrdTriangle := ⟨fun t => hO.false (.triangle t)⟩
  have hκ : IsEmpty K.OrdTetrahedron := ⟨fun t => hO.false (.tetrahedron t)⟩
  have hE' : IsEmpty L.OrdEdge := ⟨fun e => hne _ (hK.le e.2.2)⟩
  have hT' : IsEmpty L.OrdTriangle := ⟨fun t => hne _ (hK.le t.2.2.2)⟩
  have hsub : ∀ {N : PreAbstractSimplicialComplex V} [IsEmpty N.OrdEdge] [IsEmpty N.OrdTriangle]
      (Γ Γ' : State M N), Γ = Γ' := by
    rintro N _ _ ⟨o, f, _, _⟩ ⟨o', f', _, _⟩
    obtain rfl : o = o' := funext fun e => isEmptyElim e
    obtain rfl : f = f' := funext fun e => isEmptyElim e
    rfl
  let Γ : State M K := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have : Unique {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀} :=
    ⟨⟨⟨Γ, ⟨isEmptyElim, isEmptyElim⟩, hsub _ _⟩⟩, fun _ => Subtype.ext (hsub _ _)⟩
  unfold relativeStateSum
  rw [finsum_unique, finsum_unique, finprod_of_isEmpty]

/-- If the exchange of the whole boundary of the 5-simplex for the empty complex left the state sum
invariant, then the state sum of this boundary would be one. -/
theorem relativeStateSum_eq_one_of_isMoveInvariant_univ (hS : IsMoveInvariant h S Finset.univ)
    (ω : Representatives M (Fin 6)) (Γ₀ : State M _) (x : ∀ κ, Γ₀.AssocSpace true κ)
    (y : ∀ κ, Γ₀.AssocSpace false κ) :
    relativeStateSum h S ω
      ((stdSimplexBoundary.orientation 4).restrict
        (faces_onFinsupp_omittingFaces_subset Finset.univ))
      (isBoundaryPair_omittingFaces Finset.univ rfl) Γ₀ x y = 1 :=
  (hS ω Γ₀ x y).trans (relativeStateSum_eq_one h S (fun _ hs => by simpa using hs.2.2) ..)

end Published2.DouglasReutter.MoveInvarianceSanity
