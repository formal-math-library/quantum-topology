import Canon.Published2.SimplicialSet.EilenbergSubcomplex
import Canon.Lemmas.Links2.SimplicialGroup.OneVertex
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Tests for Eilenberg subcomplexes
-/

namespace Published2.SimplicialSet.EilenbergSubcomplexTests

open CategoryTheory Simplicial Opposite SimplicialGroup

universe u

variable (X : SSet.{u}) (v : X _⦋0⦌)

/-- Larger numbers give smaller subcomplexes. -/
theorem antitone : Antitone (eilenbergSubcomplex X v) :=
  fun _ _ h _ _ hx m θ hm => hx m θ (hm.trans_le h)

/-- The first one of the sequence is the whole simplicial set. -/
theorem zero_eq_top : eilenbergSubcomplex X v 0 = ⊤ := by
  ext n x
  exact ⟨fun _ => trivial, fun _ _ _ hm => absurd hm (Nat.not_lt_zero _)⟩

/-- The next one consists of the simplices with all vertices at `v`. -/
theorem mem_one_iff {n : ℕ} (x : X _⦋n⦌) :
    x ∈ (eilenbergSubcomplex X v 1).obj (op ⦋n⦌) ↔
      ∀ i : Fin (n + 1), X.map (⦋0⦌.const ⦋n⦌ i).op x = v := by
  have e : (⦋0⦌.const ⦋0⦌ 0) = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  constructor
  · intro hx i
    exact (hx 0 (⦋0⦌.const ⦋n⦌ i) one_pos).trans (by rw [e]; exact Functor.map_id_apply X _ v)
  · intro hx m θ hm
    obtain rfl : m = 0 := by omega
    rw [e, show θ = ⦋0⦌.const ⦋n⦌ (θ.toOrderHom 0) by ext i; fin_cases i; rfl]
    exact (hx _).trans (Functor.map_id_apply X _ v).symm

/-- In dimensions less than `d` only the degenerate simplices at `v` are left. -/
theorem obj_eq_singleton {n d : ℕ} (h : n < d) :
    (eilenbergSubcomplex X v d).obj (op ⦋n⦌) = {X.map (⦋n⦌.const ⦋0⦌ 0).op v} := by
  ext x
  constructor
  · intro hx
    exact (Functor.map_id_apply X _ x).symm.trans (hx n (𝟙 _) h)
  · rintro rfl m θ -
    exact (Functor.map_comp_apply X _ θ.op v).symm

/-- In dimension `d = n + 1` the simplices are those all of whose faces are degenerate at `v`, the
representatives of the elements of a homotopy group. -/
theorem mem_succ_iff {n : ℕ} (x : X _⦋n + 1⦌) :
    x ∈ (eilenbergSubcomplex X v (n + 1)).obj (op ⦋n + 1⦌) ↔
      ∀ i, X.δ i x = X.map (⦋n⦌.const ⦋0⦌ 0).op v := by
  constructor
  · intro hx i
    exact hx n (SimplexCategory.δ i) n.lt_succ_self
  · intro hx m θ hm
    have hθ : ¬ Function.Surjective θ.toOrderHom := fun h => by
      have := Fintype.card_le_of_surjective _ h
      simp only [SimplexCategory.len_mk, Fintype.card_fin] at this
      omega
    obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hθ
    rw [op_comp, Functor.map_comp_apply]
    exact (congrArg (X.map θ'.op) (hx i)).trans (Functor.map_comp_apply X _ θ'.op v).symm

/-- A simplex belongs to the subcomplex when, as a map from a standard simplex, it is constant on
the faces of dimension less than `d`. -/
theorem mem_iff_skeleton {n : ℕ} (x : X _⦋n⦌) (d : ℕ) :
    x ∈ (eilenbergSubcomplex X v d).obj (op ⦋n⦌) ↔
      ((Δ[n] : SSet.{u}).skeleton d).ι ≫ SSet.yonedaEquiv.symm x = SSet.const v := by
  constructor
  · intro hx
    let A : (Δ[n] : SSet.{u}).Subcomplex :=
      { obj k := {y | (SSet.yonedaEquiv.symm x).app k y = (SSet.const v : Δ[n] ⟶ X).app k y}
        map g y hy := by
          change (SSet.yonedaEquiv.symm x).app _ (Δ[n].map g y) =
            (SSet.const v : Δ[n] ⟶ X).app _ (Δ[n].map g y)
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
          exact congrArg (X.map g) hy }
    have h : (Δ[n] : SSet.{u}).skeleton d ≤ A :=
      iSup_le fun i => iSup_le fun z => (SSet.Subcomplex.ofSimplex_le_iff _ _).2
        (hx i (SSet.stdSimplex.objEquiv z.1) i.2)
    ext k y
    exact h k y.2
  · intro h m θ hm
    exact congrArg (fun f => f.app (op ⦋m⦌) ⟨SSet.stdSimplex.objEquiv.symm θ,
      SSet.mem_skeleton _ _ hm⟩) h

/-- An Eilenberg subcomplex of a Kan complex is a Kan complex. -/
theorem kanComplex [SSet.KanComplex X] (d : ℕ) :
    SSet.KanComplex (eilenbergSubcomplex X v d).toSSet := by
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  by_cases h : n < d
  · have hv (m : ℕ) : X.map (⦋m⦌.const ⦋0⦌ 0).op v ∈ (eilenbergSubcomplex X v d).obj (op ⦋m⦌) :=
      fun k θ _ => (Functor.map_comp_apply X _ θ.op v).symm
    refine ⟨SSet.yonedaEquiv.symm ⟨_, hv (n + 1)⟩, fun j hj => SSet.yonedaEquiv.injective ?_⟩
    have e := (SSet.yonedaEquiv (f j hj)).2 n (𝟙 _) h
    refine Subtype.ext (Eq.trans ?_ ((Functor.map_id_apply X _ _).symm.trans e).symm)
    exact (Functor.map_comp_apply X _ (SimplexCategory.δ j).op v).symm
  · have hf' : SSet.horn.IsCompatible fun j hj => f j hj ≫ (eilenbergSubcomplex X v d).ι := by
      obtain _ | n := n
      · trivial
      · exact fun j k hj hk hjk => congrArg (· ≫ (eilenbergSubcomplex X v d).ι) (hf j k hj hk hjk)
    obtain ⟨φ, hφ⟩ := SSet.KanComplex.iff.1 inferInstance _ hf'
    have hφ' (j) (hj : j ≠ i) : X.δ j (SSet.yonedaEquiv φ) = (SSet.yonedaEquiv (f j hj)).1 := by
      refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (hφ j hj))
      exact SSet.yonedaEquiv_naturality (SimplexCategory.δ j) φ
    have hx : SSet.yonedaEquiv φ ∈ (eilenbergSubcomplex X v d).obj (op ⦋n + 1⦌) := by
      intro m θ hm
      obtain ⟨j, hj, hji⟩ : ∃ j ∉ Finset.univ.image θ.toOrderHom, j ≠ i := by
        have hc : (insert i (Finset.univ.image θ.toOrderHom)).card < Fintype.card (Fin (n + 2)) := by
          refine (Finset.card_insert_le _ _).trans_lt ?_
          have := Finset.card_image_le (s := Finset.univ) (f := θ.toOrderHom)
          simp only [Finset.card_univ, Fintype.card_fin, SimplexCategory.len_mk] at this ⊢
          omega
        obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ) hc
        simp only [Finset.mem_insert, not_or] at hj
        exact ⟨j, hj.2.2, hj.2.1⟩
      obtain ⟨θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ j fun k hk =>
        hj (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
      rw [op_comp, Functor.map_comp_apply]
      exact (congrArg (X.map θ'.op) (hφ' j hji)).trans ((SSet.yonedaEquiv (f j hji)).2 m θ' hm)
    refine ⟨SSet.yonedaEquiv.symm ⟨_, hx⟩, fun j hj => SSet.yonedaEquiv.injective ?_⟩
    exact Subtype.ext (hφ' j hj)

/-- In the classifying space of a commutative group, which has one vertex and whose edges are the
elements of the group, the simplices without nontrivial edges are degenerate. -/
theorem mem_oneVertex_two_iff (A : Type u) [CommGroup A] (v : (oneVertex A) _⦋0⦌) {n : ℕ}
    (x : (oneVertex A) _⦋n⦌) :
    x ∈ (eilenbergSubcomplex (oneVertex A) v 2).obj (op ⦋n⦌) ↔ ∀ i : Fin (n + 1), x.1 i = 1 := by
  constructor
  · intro hx i
    have h := congrFun (congrArg Subtype.val (hx 1 (SimplexCategory.mkOfLe 0 i (Fin.zero_le i))
      one_lt_two)) 1
    have h' : x.1 i / x.1 0 = v.1 0 / v.1 0 := h
    rwa [x.2, div_one, div_self'] at h'
  · intro hx m θ _
    refine Subtype.ext (funext fun i => ?_)
    change x.1 (θ.toOrderHom i) / x.1 (θ.toOrderHom 0) = v.1 0 / v.1 0
    rw [hx, hx, div_self', div_self']

end Published2.SimplicialSet.EilenbergSubcomplexTests
