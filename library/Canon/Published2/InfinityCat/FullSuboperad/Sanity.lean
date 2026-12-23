import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.Links2.InfinityCat.FullSuboperad
import Canon.Published2.InfinityCat.FullSuboperad

/-!
# Tests for full suboperads

* The full suboperad of an ∞-operad spanned by a set of colours is an ∞-operad, and its inclusion
  keeps the coCartesian edges over inert maps.
* Its colours are the colours equivalent to members of the set.
* Sets with the cartesian product: the finite sets span the finite families of finite sets.
* All colours span the whole ∞-operad. No colour spans the objects over `{*}`.
-/

namespace Published2.FullSuboperadSanity

open CategoryTheory Simplicial Opposite InfinityCat
open SSet hiding fullSubcomplex

universe u

variable {O : SSet.{u}} {p : O ⟶ NFin.{u}}

/-- The full suboperad of an ∞-operad spanned by a set `D` of colours is an ∞-operad, and its
inclusion is a map of ∞-operads. -/
theorem isInfinityOperad_and_ι (hp : IsInfinityOperad p) (D : Set (Color p)) :
    IsInfinityOperad ((fullSuboperad p D).ι ≫ p) ∧
      ∀ e : (fullSuboperad p D : SSet.{u}) _⦋1⦌, NFin.IsInertEdge (p.app _ e.1) →
        IsCoCartesianEdge ((fullSuboperad p D).ι ≫ p) e → IsCoCartesianEdge p e.1 :=
  ⟨isInfinityOperad_fullSuboperad hp D, fun _ => isCoCartesianEdge_of_fullSuboperad hp⟩

/-- If the set `D` of colours is closed under equivalence, the colours of the full suboperad that it
spans are those in `D`. -/
theorem color_mem_fullSuboperad_iff [Quasicategory O] {D : Set (Color p)}
    (hD : ∀ {c d : Color p} (g : Edge (X := (underlying p : SSet.{u})) c d), IsInvertibleEdge g →
      d ∈ D → c ∈ D) (c : Color p) : c.1 ∈ (fullSuboperad p D).obj (op ⦋0⦌) ↔ c ∈ D := by
  have hc : p.app _ c.1 = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 c.2
  have hρ : (NFin.rho.{u} 1 0).edge = NFin.{u}.σ 0 (NFin.pt 1) := by
    refine (congrArg (ComposableArrows.mk₁ (C := FinPtd.{u})) (funext fun j => ?_)).trans
      (nerve.σ₀_mk₀_eq (C := FinPtd.{u}) (FinPtd.of 1)).symm
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  refine (mem_fullSuboperad_iff_of_rho hD hc (c := fun _ => c) (e := fun _ => O.σ 0 c.1)
    fun i => ⟨δ_comp_σ_succ_apply (0 : Fin 1) _, δ_comp_σ_self_apply (0 : Fin 1) _, ?_,
      isCoCartesianEdge_σ_zero (D := FinPtd) (innerFibration_of_quasicategory_nerve _) _⟩).trans
    ⟨fun h => h 0, fun h _ => h⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (σ_naturality_apply p 0 c.1).trans ((congrArg _ hc).trans hρ.symm)

/-- All colours of an ∞-operad span the whole of it. -/
theorem fullSuboperad_univ (hp : IsInfinityOperad p) : fullSuboperad p Set.univ = ⊤ := by
  refine top_le_iff.1 fun Δ x _ v => ?_
  obtain ⟨⟨n⟩, hn⟩ := (nerveEquiv (C := FinPtd.{u})).symm.surjective (p.app _ (O.map v.op x))
  refine ⟨n, hn.symm, fun i => ?_⟩
  obtain ⟨e, h₁, h₂, h₃⟩ := hp.2.1 _ _ (NFin.isInertEdge_rho n i) ((NFin.rho n i).src_eq.trans hn)
  exact ⟨⟨O.δ 0 e, (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply p 0 e).trans
    ((congrArg _ h₂).trans (NFin.rho n i).tgt_eq))⟩, trivial, e, h₁, rfl, h₂, h₃⟩

/-- No colours span the objects without colours, those over the one-point set. -/
theorem mem_fullSuboperad_empty_iff (x : O _⦋0⦌) :
    x ∈ (fullSuboperad p ∅).obj (op ⦋0⦌) ↔ p.app _ x = NFin.pt 0 := by
  refine vertex_mem_fullSuboperad_iff.trans
    ⟨fun ⟨n, hn, h⟩ => ?_, fun h => ⟨0, h, fun i => i.elim0⟩⟩
  rcases n with _ | n
  exacts [hn, (h 0).elim fun _ h => h.1.elim]

/-- In the ∞-operad of sets with the cartesian product, whose objects are the finite families of
sets, the finite sets span the families of finite sets. -/
theorem mem_fullSuboperad_finite_iff {n : ℕ} (X : Fin n → Type) :
    (nerveEquiv.symm ⟨n, X⟩ : (nerve TypeProd) _⦋0⦌) ∈ (fullSuboperad TypeProd.proj
        {c | ∃ A : Type, Finite A ∧ c.1 = nerveEquiv.symm (TypeProd.single.obj A)}).obj (op ⦋0⦌) ↔
      ∀ i, Finite (X i) := by
  refine vertex_mem_fullSuboperad_iff.trans ⟨fun ⟨m, hm, h⟩ i => ?_, fun h =>
    ⟨n, ?_, fun i => ⟨⟨nerveEquiv.symm (TypeProd.single.obj (X i)),
      (vertex_mem_fibre_iff _ _ _).2 ?_⟩, ⟨X i, h i, rfl⟩,
      ComposableArrows.mk₁ (TypeProd.evalHom i X), ?_, ?_, ?_,
      TypeProd.isCoCartesianEdge_evalHom i X⟩⟩⟩
  · obtain rfl : n = m := congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).card) hm
    obtain ⟨c, ⟨A, hA, hc⟩, e, h₁, h₀, hp, he⟩ := h i
    obtain ⟨M, f, rfl⟩ := TypeProd.exists_eq_mk₁_of_δ e ((congrArg _ h₁).trans hm) (h₀.trans hc)
    obtain rfl : M = X := by
      have h : (TypeProd.fam n).obj M = ⟨n, X⟩ :=
        congrArg (fun s : ComposableArrows TypeProd 0 => s.obj 0) h₁
      exact eq_of_heq (TypeProd.mk.inj h).2
    obtain ⟨a⟩ := TypeProd.nonempty_equiv_of_isCoCartesianEdge f (TypeProd.evalHom i M) he
      (TypeProd.isCoCartesianEdge_evalHom i M) (TypeProd.index_eq_of_proj_app_mk₁ f _ hp)
    exact Finite.of_equiv A a
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl
  · exact nerveMap_app_mk₁ TypeProd.index _

end Published2.FullSuboperadSanity
